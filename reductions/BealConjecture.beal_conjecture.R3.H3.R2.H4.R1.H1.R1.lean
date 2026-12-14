import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Symmetry Normalization, Universal Mod-8/Mod-3 Cyclotomic Locks, Quintic/Gauss Norms, and Small-`s` Eliminations for Unramified `(p, p, r)` (`p = 5 ∨ r = 5`)
Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H1`

Proves unconditionally in `main` for the unramified `(p, p, r)` wall `u + v = s^r`,
`(u^p + v^p)/(u + v) = t^r` (`p, r ≥ 5` distinct primes with `p = 5 ∨ r = 5`):
1. **Symmetry normalization (`0 < v < u`):**
   Kills `u = v` (coprimality forces `u = v = 1`, contradicting `32 ≤ s^r = 2`) and swaps
   `u, v` if needed to enforce `0 < v < u`.
2. **Universal mod-8 & mod-3 cyclotomic locks (all odd primes `p, r ≥ 5`):**
   * `2 ∣ s → t % 8 = p % 8` (via `cofactor_zmod_eq (m := 8)` and `t^r ≡ t (mod 8)`).
   * `3 ∣ s → t % 3 = p % 3` (via `cofactor_zmod_eq (m := 3)` and `t^r ≡ t (mod 3)`).
3. **Branch `H1` (`p = 5`, `7 ≤ r` prime):**
   Proves exact quintic norm equation **`4 * t^r + s^(4*r) = 5 * (u^2 + v^2)^2`**,
   `2 ∣ s → t % 40 = 21`, `3 ∣ s → t % 30 = 11`, kills `s = 2` (`t < 16` vs `t % 40 = 21`)
   ⇒ **`3 ≤ s`**, and proves **`61 ≤ t`** (via `16 * 54^r < 81^r ≤ 16 * t^r`).
4. **Branch `H2` (`p = 7`, `r = 5`):**
   Proves exact Gauss norm identity
   **`4 * t^5 = (s^5 * (2*u^2 - 3*u*v + 2*v^2))^2 + 7 * (u*v*(u - v))^2`** over `ℤ`,
   `2 ∣ s → t % 56 = 15`, `3 ∣ s → t % 42 = 1`, kills `s = 2` (`t = 15` fails `14 ∣ 3 - 1`)
   ⇒ **`3 ≤ s`**, and raises the floor to **`337 ≤ t`** (`3^30 ≤ 64 * t^5`, `17 ∣ 323`).
5. **Branch `H3` (`11 ≤ p` prime, `r = 5`):**
   Raises the floor to **`257 ≤ t`** (`256^5 = 16^10 ≤ t^5`, `t % 2 = 1`) with the universal
   mod-8 and mod-3 locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1

/-- `p = 5, 7 ≤ r` unramified `(5, 5, r)` branch with `0 < v < u`, floors `3 ≤ s` and
`61 ≤ t`, exact quintic norm `4 * t^r + s^(4*r) = 5 * (u^2 + v^2)^2`, and locks
`2 ∣ s → t % 40 = 21`, `3 ∣ s → t % 30 = 11`. -/
def H1 : Prop :=
  ∀ u v r s t : ℕ, 0 < v → v < u → u.Coprime v → r.Prime → 7 ≤ r →
    ¬ 5 ∣ u + v → ¬ 5 ∣ s → ¬ 5 ∣ t → u + v = s ^ r →
    3 ≤ s → 61 ≤ t → t % 10 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t < s ^ 4 → (s ^ 4) ^ r ≤ 16 * t ^ r →
    4 * t ^ r + s ^ (4 * r) = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (2 ∣ s → t % 40 = 21) →
    (3 ∣ s → t % 30 = 11) →
    (u ^ 5 + v ^ 5) / (u + v) ≠ t ^ r

/-- `p = 7, r = 5` unramified `(7, 7, 5)` branch with `0 < v < u`, floors `3 ≤ s` and
`337 ≤ t`, exact Gauss norm identity over `ℤ`, and locks `2 ∣ s → t % 56 = 15`,
`3 ∣ s → t % 42 = 1`. -/
def H2 : Prop :=
  ∀ u v s t : ℕ, 0 < v → v < u → u.Coprime v →
    ¬ 7 ∣ u + v → ¬ 7 ∣ s → ¬ 7 ∣ t → u + v = s ^ 5 →
    3 ≤ s → 337 ≤ t → t % 14 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → s ^ 30 ≤ 64 * t ^ 5 →
    4 * (t : ℤ) ^ 5 =
      ((s : ℤ) ^ 5 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (2 ∣ s → t % 56 = 15) →
    (3 ∣ s → t % 42 = 1) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ 5

/-- `11 ≤ p, r = 5` unramified `(p, p, 5)` branch with `0 < v < u`, floor `257 ≤ t`,
universal mod-8 lock `2 ∣ s → t % 8 = p % 8`, and universal mod-3 lock `3 ∣ s → t % 3 = p % 3`. -/
def H3 : Prop :=
  ∀ u v p s t : ℕ, 0 < v → v < u → u.Coprime v → p.Prime → 11 ≤ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ 5 →
    2 ≤ s → 2 * p + 1 ≤ t → 257 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ 5 ≤ 2 ^ (p - 1) * t ^ 5 →
    (2 ∣ s → t % 8 = p % 8) →
    (3 ∣ s → t % 3 = p % 3) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ 5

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
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero,
          mul_one, pow_one]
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

private theorem dvd2_s_mod8 {p r u v s t : ℕ} (hpodd : Odd p) (hrodd : Odd r) (hr5 : 5 ≤ r)
    (hv_pos : 0 < v) (hvs : v.Coprime s) (ht_odd : t % 2 = 1) (hS : u + v = s ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) (h2s : 2 ∣ s) : t % 8 = p % 8 := by
  obtain ⟨k, hk⟩ := h2s
  have h8 : 8 ∣ u + v := by
    have h2r : 2 ^ r ∣ s ^ r := pow_dvd_pow_of_dvd ⟨k, hk⟩ r
    have h8_2r : 8 ∣ 2 ^ r := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact pow_dvd_pow 2 (by omega)
    rw [hS]; exact dvd_trans h8_2r h2r
  have hv_odd : v % 2 = 1 := by
    by_contra hne
    have h2g : 2 ∣ v.gcd s := Nat.dvd_gcd ⟨v / 2, by omega⟩ ⟨k, hk⟩
    rw [hvs.gcd_eq_one] at h2g; omega
  have hZ := cofactor_zmod_eq (m := 8) hpodd (by omega) h8
  rw [hQ, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 8) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod v 8]
    have hvm : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
    rcases hvm with h | h | h | h <;> rw [h] <;> decide
  have hvp : (v : ZMod 8) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have ht2 : (t : ZMod 8) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod t 8]
    have htm : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rcases htm with h | h | h | h <;> rw [h] <;> decide
  have htr : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    obtain ⟨m, hm⟩ := hrodd
    rw [hm, pow_succ, pow_mul, ht2, one_pow, one_mul]
  rw [hvp, mul_one, htr] at hZ
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

private theorem dvd3_s_mod3 {p r u v s t : ℕ} (hpodd : Odd p) (hrodd : Odd r) (hr5 : 5 ≤ r)
    (hv_pos : 0 < v) (hvs : v.Coprime s) (hst : s.Coprime t) (hS : u + v = s ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) (h3s : 3 ∣ s) : t % 3 = p % 3 := by
  have h3 : 3 ∣ u + v := by rw [hS]; exact dvd_pow h3s (by omega)
  have hnot3v : ¬ 3 ∣ v := fun h3v => by
    have h3g : 3 ∣ v.gcd s := Nat.dvd_gcd h3v h3s
    rw [hvs.gcd_eq_one] at h3g; omega
  have hnot3t : ¬ 3 ∣ t := fun h3t => by
    have h3g : 3 ∣ s.gcd t := Nat.dvd_gcd h3s h3t
    rw [hst.gcd_eq_one] at h3g; omega
  have hZ := cofactor_zmod_eq (m := 3) hpodd (by omega) h3
  rw [hQ, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 3) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod v 3]
    have hvm : v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases hvm with h | h <;> rw [h] <;> decide
  have hvp : (v : ZMod 3) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ := hpodd
    rw [show p - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have ht2 : (t : ZMod 3) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod t 3]
    have htm : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases htm with h | h <;> rw [h] <;> decide
  have htr : (t : ZMod 3) ^ r = (t : ZMod 3) := by
    obtain ⟨m, hm⟩ := hrodd
    rw [hm, pow_succ, pow_mul, ht2, one_pow, one_mul]
  rw [hvp, mul_one, htr] at hZ
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

private theorem sixteen_mul_two_pow_lt_three_pow : ∀ r : ℕ, 7 ≤ r → 16 * 2 ^ r < 3 ^ r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases hm6 : m = 6
    · subst hm6; norm_num
    · have ih' := ih (by omega)
      rw [pow_succ, pow_succ]
      omega

private theorem solve_ordered (h1 : H1) (h2 : H2) (h3 : H3)
    {u v p r s t : ℕ} (hv : 0 < v) (hvu : v < u) (huv : u.Coprime v)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r.Prime) (hr5 : 5 ≤ r) (hrp : r ≠ p)
    (h5 : p = 5 ∨ r = 5) (hnpS : ¬ p ∣ u + v) (hnps : ¬ p ∣ s) (hnpt : ¬ p ∣ t)
    (hS : u + v = s ^ r) (hs2 : 2 ≤ s) (ht_ge : 2 * p + 1 ≤ t) (ht_mod : t % (2 * p) = 1)
    (ht_odd : t % 2 = 1) (hus : u.Coprime s) (hvs : v.Coprime s) (hst : s.Coprime t)
    (ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1)
    (ht_lt : t < s ^ (p - 1)) (hcheb : (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) : False := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hmod8 : 2 ∣ s → t % 8 = p % 8 := dvd2_s_mod8 hpodd hrodd hr5 hv hvs ht_odd hS hQ
  have hmod3 : 3 ∣ s → t % 3 = p % 3 := dvd3_s_mod3 hpodd hrodd hr5 hv hvs hst hS hQ
  rcases h5 with rfl | rfl
  · have hr7 : 7 ≤ r := by
      by_contra hlt
      have hr6 : r = 6 := by omega
      subst hr6; exact absurd hr (by decide)
    have hcheb5 : (s ^ 4) ^ r ≤ 16 * t ^ r := by
      simpa only [show (2 : ℕ) ^ (5 - 1) = 16 by decide] using hcheb
    have hmul5 : (u + v) * t ^ r = u ^ 5 + v ^ 5 := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
    have hnorm5 : 4 * t ^ r + s ^ (4 * r) = 5 * (u ^ 2 + v ^ 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + v)
      calc (u + v) * (4 * t ^ r + s ^ (4 * r))
          = 4 * ((u + v) * t ^ r) + (u + v) * (s ^ r) ^ 4 := by
            rw [Nat.mul_comm 4 r, pow_mul]; ring
        _ = 4 * (u ^ 5 + v ^ 5) + (u + v) * (u + v) ^ 4 := by rw [hmul5, hS]
        _ = (u + v) * (5 * (u ^ 2 + v ^ 2) ^ 2) := by ring
    have hmod40 : 2 ∣ s → t % 40 = 21 := fun h2s => by
      have h8 := hmod8 h2s; omega
    have hmod30 : 3 ∣ s → t % 30 = 11 := fun h3s => by
      have h3 := hmod3 h3s; omega
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have hs_eq : s = 2 := by omega
      subst hs_eq
      have h40 := hmod40 ⟨1, rfl⟩
      norm_num at ht_lt; omega
    have ht61 : 61 ≤ t := by
      have h81 : 81 ^ r ≤ 16 * t ^ r := by
        have h1' : (3 ^ 4) ^ r ≤ (s ^ 4) ^ r :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hs3 4) r
        simpa only [show (3 : ℕ) ^ 4 = 81 by decide] using le_trans h1' hcheb5
      have h54_lt : 16 * 54 ^ r < 81 ^ r := by
        have hlt := sixteen_mul_two_pow_lt_three_pow r hr7
        have hmul := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by decide : 0 < 27) r)
        calc 16 * 54 ^ r = 16 * (2 * 27) ^ r := by rw [show (54 : ℕ) = 2 * 27 by decide]
          _ = 16 * 2 ^ r * 27 ^ r := by rw [mul_pow]; ring
          _ < 3 ^ r * 27 ^ r := hmul
          _ = (3 * 27) ^ r := (mul_pow 3 27 r).symm
          _ = 81 ^ r := by rw [show (3 : ℕ) * 27 = 81 by decide]
      have h54t : 54 ^ r < t ^ r := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h54_lt h81)
      have ht55 : 55 ≤ t := by
        by_contra hlt
        have : t ^ r ≤ 54 ^ r := Nat.pow_le_pow_left (by omega) r
        omega
      omega
    exact h1 u v r s t hv hvu huv hr hr7 hnpS hnps hnpt hS hs3 ht61 ht_mod ht_odd
      hus hvs hst ht_primes ht_lt hcheb5 hnorm5 hmod40 hmod30 hQ
  · have hp_cases : p = 7 ∨ 11 ≤ p := by
      by_cases h11 : 11 ≤ p
      · exact Or.inr h11
      · interval_cases p
        · exfalso; exact hrp rfl
        · exfalso; exact absurd hp (by decide)
        · exact Or.inl rfl
        · exfalso; exact absurd hp (by decide)
        · exfalso; exact absurd hp (by decide)
        · exfalso; exact absurd hp (by decide)
    rcases hp_cases with rfl | hp11
    · have hcheb7 : s ^ 30 ≤ 64 * t ^ 5 := by
        simpa only [show (s ^ (7 - 1)) ^ 5 = s ^ 30 by ring,
          show (2 : ℕ) ^ (7 - 1) = 64 by decide] using hcheb
      have hmod56 : 2 ∣ s → t % 56 = 15 := fun h2s => by
        have h8 := hmod8 h2s; omega
      have hmod42 : 3 ∣ s → t % 42 = 1 := fun h3s => by
        have h3 := hmod3 h3s; omega
      have hs3 : 3 ≤ s := by
        by_contra hlt
        have hs_eq : s = 2 := by omega
        subst hs_eq
        have h56 := hmod56 ⟨1, rfl⟩
        have ht15 : t = 15 := by norm_num at ht_lt; omega
        subst ht15
        exact absurd (ht_primes 3 (by decide) (by decide)) (by decide)
      have ht337 : 337 ≤ t := by
        have h3pow : 3 ^ 30 ≤ s ^ 30 := Nat.pow_le_pow_left hs3 30
        have ht318 : 318 ≤ t := by
          by_contra hlt
          have : t ^ 5 ≤ 317 ^ 5 := Nat.pow_le_pow_left (by omega) 5
          norm_num at h3pow this; omega
        have ht323 : 323 ≤ t := by omega
        by_cases h323 : t = 323
        · subst h323
          exact absurd (ht_primes 17 (by decide) (by decide)) (by decide)
        · omega
      have hmul7 : (u + v) * t ^ 5 = u ^ 7 + v ^ 7 := by
        rw [← hQ]
        exact Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
      have hmul7Z : ((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ 5 = (u : ℤ) ^ 7 + (v : ℤ) ^ 7 := by
        exact_mod_cast hmul7
      have hSZ : (u : ℤ) + (v : ℤ) = (s : ℤ) ^ 5 := by exact_mod_cast hS
      have hgauss7 : 4 * (t : ℤ) ^ 5 =
          ((s : ℤ) ^ 5 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
          7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 := by
        apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
        calc ((u : ℤ) + (v : ℤ)) * (4 * (t : ℤ) ^ 5)
            = 4 * (((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ 5) := by ring
          _ = 4 * ((u : ℤ) ^ 7 + (v : ℤ) ^ 7) := by rw [hmul7Z]
          _ = ((u : ℤ) + (v : ℤ)) * ((((u : ℤ) + (v : ℤ)) *
                (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
                7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by ring
          _ = ((u : ℤ) + (v : ℤ)) * (((s : ℤ) ^ 5 *
                (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
                7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2) := by rw [hSZ]
      exact h2 u v s t hv hvu huv hnpS hnps hnpt hS hs3 ht337 ht_mod ht_odd
        hus hvs hst ht_primes ht_lt hcheb7 hgauss7 hmod56 hmod42 hQ
    · have ht257 : 257 ≤ t := by
        have h2s : (2 ^ (p - 1)) ^ 5 ≤ (s ^ (p - 1)) ^ 5 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hs2 (p - 1)) 5
        have hsplit : (2 ^ (p - 1)) ^ 5 = 2 ^ (p - 1) * 16 ^ (p - 1) := by
          rw [← pow_mul, Nat.mul_comm (p - 1) 5, pow_mul, show (2 : ℕ) ^ 5 = 2 * 16 by decide, mul_pow]
        have h16le : 16 ^ (p - 1) ≤ t ^ 5 :=
          Nat.le_of_mul_le_mul_left (by rw [← hsplit]; exact le_trans h2s hcheb)
            (pow_pos (by decide : 0 < 2) (p - 1))
        have h256le : 256 ^ 5 ≤ t ^ 5 := by
          have h10 : 16 ^ 10 ≤ 16 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)
          have hpow : (256 : ℕ) ^ 5 = 16 ^ 10 := by norm_num
          omega
        have ht256 : 256 ≤ t := by
          by_contra hlt
          have : t ^ 5 < 256 ^ 5 := Nat.pow_lt_pow_left (by omega) (by decide : 5 ≠ 0)
          omega
        omega
      exact h3 u v p s t hv hvu huv hp hp11 hnpS hnps hnpt hS hs2 ht_ge ht257 ht_mod ht_odd
        hus hvs hst ht_primes ht_lt hcheb hmod8 hmod3 hQ

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H1 := by
  intro h1 h2 h3 u v p r s t hu hv huv hp hp5 hr hr5 hrp h5 hnpS hnps hnpt hS hs2 ht_ge
    ht_mod ht_odd hus hvs hst ht_primes ht_lt hcheb _hpar hQ
  rcases lt_trichotomy v u with hvu | heq_uv | huv_lt
  · exact solve_ordered h1 h2 h3 hv hvu huv hp hp5 hr hr5 hrp h5 hnpS hnps hnpt hS hs2 ht_ge
      ht_mod ht_odd hus hvs hst ht_primes ht_lt hcheb hQ
  · subst heq_uv
    have hv1 : v = 1 := by
      have hg : v.gcd v = 1 := huv.gcd_eq_one
      rw [Nat.gcd_self] at hg; exact hg
    subst hv1
    have h32 : 32 ≤ s ^ r := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr5
        _ ≤ s ^ r := Nat.pow_le_pow_left hs2 r
    omega
  · have hS' : v + u = s ^ r := by omega
    have hnpS' : ¬ p ∣ v + u := by rwa [Nat.add_comm]
    have hQ' : (v ^ p + u ^ p) / (v + u) = t ^ r := by
      rwa [Nat.add_comm v u, Nat.add_comm (v ^ p) (u ^ p)]
    exact solve_ordered h1 h2 h3 hu huv_lt huv.symm hp hp5 hr hr5 hrp h5 hnpS' hnps hnpt hS'
      hs2 ht_ge ht_mod ht_odd hvs hus hst ht_primes ht_lt hcheb hQ'

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1
